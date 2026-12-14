import boto3
import time
def start_ec2_instance(region, ami_id, instance_type, security_group_id, disk_size, availability_zone, key_name, instance_name):
    """
    Launches an EC2 instance with the given specifications.

    Parameters:
        region (str): AWS region (e.g., 'us-east-1').
        ami_id (str): AMI ID for the instance (e.g., 'ami-12345678').
        security_group_id (str): Security group ID (e.g., 'sg-xxxxxxxx').
        disk_size (int): Storage size in GB.
        iops (int): Provisioned IOPS for the volume (for io1/io2/gp3).
        throughput (int): Throughput (in MB/s) for gp3 volumes.
        key_name (str): Name of the SSH key pair.
        instance_name (str): Tag name for the instance.

    Returns:
        str: Instance ID of the launched EC2 instance.
    """
    ec2 = boto3.client("ec2", region_name=region)


    if availability_zone is not None:
        response = ec2.run_instances(
            ImageId=ami_id,
            InstanceType=instance_type,  # Change if needed
            MinCount=1,
            MaxCount=1,
            KeyName=key_name,
            Placement={"AvailabilityZone": availability_zone},
            SecurityGroupIds=[security_group_id],
            BlockDeviceMappings=[
                {
                    "DeviceName": "/dev/sda1",  # Root volume
                    "Ebs": {
                        "VolumeSize": disk_size,  # Custom disk size
                        "DeleteOnTermination": True,
                        "VolumeType": "gp3"  # General Purpose SSD
                        #"Iops": iops,  # Only applies to io1, io2, gp3 volumes
                        #"Throughput": throughput  # Only applies to gp3 volumes

                    }
                }
            ],
            TagSpecifications=[
                {
                    "ResourceType": "instance",
                    "Tags": [{"Key": "Name", "Value": instance_name}]
                }
            ]
        )
        instance_id = response["Instances"][0]["InstanceId"]
        print(f"EC2 Instance {instance_id} launched successfully in {region}!")
        return instance_id
    else:
        response = ec2.run_instances(
            ImageId=ami_id,
            InstanceType=instance_type,  # Change if needed
            MinCount=1,
            MaxCount=1,
            KeyName=key_name,
            SecurityGroupIds=[security_group_id],
            BlockDeviceMappings=[
                {
                    "DeviceName": "/dev/sda1",  # Root volume
                    "Ebs": {
                        "VolumeSize": disk_size,  # Custom disk size
                        "DeleteOnTermination": True,
                        "VolumeType": "gp3"  # General Purpose SSD
                        #"Iops": iops,  # Only applies to io1, io2, gp3 volumes
                        #"Throughput": throughput  # Only applies to gp3 volumes

                    }
                }
            ],
            TagSpecifications=[
                {
                    "ResourceType": "instance",
                    "Tags": [{"Key": "Name", "Value": instance_name}]
                }
            ]
        )
        instance_id = response["Instances"][0]["InstanceId"]
        print(f"EC2 Instance {instance_id} launched successfully in {region}!")
        return instance_id

def get_instance_public_ip(region, instance_name):
    """
    Fetches the public IP address of an EC2 instance by its Name tag.

    Parameters:
        region (str): AWS region (e.g., 'us-east-1').
        instance_name (str): Name tag of the instance.

    Returns:
        str: Public IP address if found, else None.
    """
    ec2 = boto3.client("ec2", region_name=region)

    # Describe instances filtering by the "Name" tag
    response = ec2.describe_instances(
        Filters=[
            {"Name": "tag:Name", "Values": [instance_name]},
            {"Name": "instance-state-name", "Values": ["running"]}  # Only running instances
        ]
    )

    # Extract the public IP address
    for reservation in response["Reservations"]:
        for instance in reservation["Instances"]:
            if "PublicIpAddress" in instance:
                return instance["PublicIpAddress"]

    return None  # Return None if no matching instance was found

def terminate_ec2_instance(region, instance_name):
    """
    Stops or terminates an EC2 instance by its Name tag.

    Parameters:
        region (str): AWS region (e.g., 'us-east-1').
        instance_name (str): Name tag of the instance.
        action (str): "stop" to stop the instance, "terminate" to delete it.

    Returns:
        str: Message confirming the action taken.
    """
    ec2 = boto3.client("ec2", region_name=region)

    # Find instance ID based on Name tag
    response = ec2.describe_instances(
        Filters=[
            {"Name": "tag:Name", "Values": [instance_name]},
            {"Name": "instance-state-name", "Values": ["running", "pending"]}  # Only target active instances
        ]
    )

    instance_ids = [
        instance["InstanceId"]
        for reservation in response["Reservations"]
        for instance in reservation["Instances"]
    ]

    if not instance_ids:
        return f"No running instance found with name '{instance_name}'"
    
    ec2.terminate_instances(InstanceIds=instance_ids)
    return f"Terminating instance(s) {', '.join(instance_ids)} with name '{instance_name}'"

def stop_ec2_instance(region, instance_name):
    """
    Stops or terminates an EC2 instance by its Name tag.

    Parameters:
        region (str): AWS region (e.g., 'us-east-1').
        instance_name (str): Name tag of the instance.
        action (str): "stop" to stop the instance, "terminate" to delete it.

    Returns:
        str: Message confirming the action taken.
    """
    ec2 = boto3.client("ec2", region_name=region)

    # Find instance ID based on Name tag
    response = ec2.describe_instances(
        Filters=[
            {"Name": "tag:Name", "Values": [instance_name]},
            {"Name": "instance-state-name", "Values": ["running", "pending"]}  # Only target active instances
        ]
    )

    instance_ids = [
        instance["InstanceId"]
        for reservation in response["Reservations"]
        for instance in reservation["Instances"]
    ]

    if not instance_ids:
        return f"No running instance found with name '{instance_name}'"
    
    ec2.stop_instances(InstanceIds=instance_ids)
    return f"Terminating instance(s) {', '.join(instance_ids)} with name '{instance_name}'"

def wait_for_initialized_ip_address(region, instance_name):
    """
    Waits until an EC2 instance with a given Name tag is fully initialized.

    Parameters:
        region (str): AWS region (e.g., 'us-east-1').
        instance_name (str): Name tag of the instance.

    Returns:
        str: Public IP address of the instance once it's ready, or None if not found.
    """
    ec2 = boto3.client("ec2", region_name=region)

    # Find instance ID by Name tag
    response = ec2.describe_instances(
        Filters=[
            {"Name": "tag:Name", "Values": [instance_name]},
            {"Name": "instance-state-name", "Values": ["pending", "running"]}
        ]
    )

    instances = [
        instance for reservation in response["Reservations"]
        for instance in reservation["Instances"]
    ]

    if not instances:
        print(f"No active instance found with name '{instance_name}'")
        return None

    instance_id = instances[0]["InstanceId"]
    print(f"Found instance {instance_id} with name '{instance_name}', waiting for initialization...")

    # Wait until the instance is running
    ec2_resource = boto3.resource("ec2", region_name=region)
    instance = ec2_resource.Instance(instance_id)
    instance.wait_until_running()

    # Wait for system and instance status checks to be "ok"
    while True:
        response = ec2.describe_instance_status(InstanceIds=[instance_id])
        statuses = response.get("InstanceStatuses", [])

        if statuses and statuses[0]["InstanceStatus"]["Status"] == "ok" and statuses[0]["SystemStatus"]["Status"] == "ok":
            print(f"Instance {instance_id} is fully initialized!")
            break
        else:
            print("Waiting for status checks to complete...")
            time.sleep(10)  # Polling interval

    # Fetch and return the public IP address
    instance.load()  # Refresh instance details
    return (instance.public_ip_address, instance.private_ip_address)
    
